import LanternProofs.RISCV64.lantern_payload_vote.Read7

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

def group7Trace (e : Env) (a : Args) :=
  [quietEvent e 215,
   quietEvent e 216,
   readEvent e 217 (a.view+0),
   quietEvent e 218,
   quietEvent e 219,
   quietEvent e 220,
   quietEvent e 221,
   quietEvent e 222,
   readEvent e 223 (a.view+8),
   quietEvent e 224,
   quietEvent e 225,
   quietEvent e 226]

theorem doGroup7 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b215 : SailMachine} {s215 : CPU}
    (p215 : At a.preset e b215 s215 215)
    (hb : get s215 28 = matching ref a 7)
    (hi : get s215 6 = accumulate ref a 7) :
    ∃ b t, At a.preset e b t 227 ∧
      get t 28 = nibbles (matching ref a 7) ∧
      get t 6 = accumulate ref a 7 ∧
      Fragment e b215 s215 b t (group7Trace e a) := by
  let s216 := aluCpu s215 29 (get s215 28)
  obtain ⟨b216,p216,w215⟩ := liftALU (i := ⟨215,by decide⟩) p215
    (retireAddi _ _ p215.core.agrees p215.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s215 (atIns a.preset 215) = s216 from by change aluCpu s215 29 (get s215 28+0#64) = s216;rw [BitVec.add_zero])
  have p216 : At a.preset e b216 s216 216 := p216
  let s217 := aluCpu s216 29 (get s216 29 >>> 1)
  obtain ⟨b217,p217,w216⟩ := liftALU (i := ⟨216,by decide⟩) p216
    (retireSrl _ _ p216.core.agrees p216.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s216 (atIns a.preset 216) = s217 from rfl)
  have p217 : At a.preset e b217 s217 217 := p217
  let s218 := aluCpu s217 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b218,p218,w217⟩ := loadWord he ha (i := ⟨217,by decide⟩) p217 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p218 : At a.preset e b218 s218 218 := p218
  let s219 := aluCpu s218 29 (get s218 29 &&& get s218 31)
  obtain ⟨b219,p219,w218⟩ := liftALU (i := ⟨218,by decide⟩) p218
    (retireAnd _ _ p218.core.agrees p218.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s218 (atIns a.preset 218) = s219 from rfl)
  have p219 : At a.preset e b219 s219 219 := p219
  let s220 := aluCpu s219 28 (get s219 28 &&& get s219 31)
  obtain ⟨b220,p220,w219⟩ := liftALU (i := ⟨219,by decide⟩) p219
    (retireAnd _ _ p219.core.agrees p219.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s219 (atIns a.preset 219) = s220 from rfl)
  have p220 : At a.preset e b220 s220 220 := p220
  let s221 := aluCpu s220 28 (get s220 28 + get s220 29)
  obtain ⟨b221,p221,w220⟩ := liftALU (i := ⟨220,by decide⟩) p220
    (retireAdd _ _ p220.core.agrees p220.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s220 (atIns a.preset 220) = s221 from rfl)
  have p221 : At a.preset e b221 s221 221 := p221
  let s222 := aluCpu s221 29 (get s221 28)
  obtain ⟨b222,p222,w221⟩ := liftALU (i := ⟨221,by decide⟩) p221
    (retireAddi _ _ p221.core.agrees p221.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s221 (atIns a.preset 221) = s222 from by change aluCpu s221 29 (get s221 28+0#64) = s222;rw [BitVec.add_zero])
  have p222 : At a.preset e b222 s222 222 := p222
  let s223 := aluCpu s222 29 (get s222 29 >>> 2)
  obtain ⟨b223,p223,w222⟩ := liftALU (i := ⟨222,by decide⟩) p222
    (retireSrl _ _ p222.core.agrees p222.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s222 (atIns a.preset 222) = s223 from rfl)
  have p223 : At a.preset e b223 s223 223 := p223
  let s224 := aluCpu s223 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b224,p224,w223⟩ := loadWord he ha (i := ⟨223,by decide⟩) p223 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p224 : At a.preset e b224 s224 224 := p224
  let s225 := aluCpu s224 29 (get s224 29 &&& get s224 31)
  obtain ⟨b225,p225,w224⟩ := liftALU (i := ⟨224,by decide⟩) p224
    (retireAnd _ _ p224.core.agrees p224.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s224 (atIns a.preset 224) = s225 from rfl)
  have p225 : At a.preset e b225 s225 225 := p225
  let s226 := aluCpu s225 28 (get s225 28 &&& get s225 31)
  obtain ⟨b226,p226,w225⟩ := liftALU (i := ⟨225,by decide⟩) p225
    (retireAnd _ _ p225.core.agrees p225.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s225 (atIns a.preset 225) = s226 from rfl)
  have p226 : At a.preset e b226 s226 226 := p226
  let s227 := aluCpu s226 28 (get s226 28 + get s226 29)
  obtain ⟨b227,p227,w226⟩ := liftALU (i := ⟨226,by decide⟩) p226
    (retireAdd _ _ p226.core.agrees p226.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s226 (atIns a.preset 226) = s227 from rfl)
  have p227 : At a.preset e b227 s227 227 := p227
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w215 w216) w217) w218) w219) w220) w221) w222) w223) w224) w225) w226)
  refine ⟨b227,s227,p227,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s216,s217,s218,s219,s220,s221,s222,s223,s224,s225,s226,s227,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s216,s217,s218,s219,s220,s221,s222,s223,s224,s225,s226,s227,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
