import LanternProofs.RISCV64.lantern_payload_vote.Group7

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

def count7Trace (e : Env) (a : Args) :=
  [quietEvent e 227,
   quietEvent e 228,
   readEvent e 229 (a.view+16),
   quietEvent e 230,
   quietEvent e 231,
   quietEvent e 232,
   quietEvent e 233,
   quietEvent e 234,
   readEvent e 235 (a.view+24),
   quietEvent e 236,
   quietEvent e 237,
   quietEvent e 238,
   quietEvent e 239]

theorem doCount7 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b227 : SailMachine} {s227 : CPU}
    (p227 : At a.preset e b227 s227 227)
    (hb : get s227 28 = nibbles (matching ref a 7))
    (hi : get s227 6 = accumulate ref a 7) :
    ∃ b t, At a.preset e b t 240 ∧
      get t 6 = accumulate ref a 8 ∧
      Fragment e b227 s227 b t (count7Trace e a) := by
  let s228 := aluCpu s227 29 (get s227 28)
  obtain ⟨b228,p228,w227⟩ := liftALU (i := ⟨227,by decide⟩) p227
    (retireAddi _ _ p227.core.agrees p227.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s227 (atIns a.preset 227) = s228 from by change aluCpu s227 29 (get s227 28+0#64) = s228;rw [BitVec.add_zero])
  have p228 : At a.preset e b228 s228 228 := p228
  let s229 := aluCpu s228 29 (get s228 29 >>> 4)
  obtain ⟨b229,p229,w228⟩ := liftALU (i := ⟨228,by decide⟩) p228
    (retireSrl _ _ p228.core.agrees p228.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s228 (atIns a.preset 228) = s229 from rfl)
  have p229 : At a.preset e b229 s229 229 := p229
  let s230 := aluCpu s229 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b230,p230,w229⟩ := loadWord he ha (i := ⟨229,by decide⟩) p229 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p230 : At a.preset e b230 s230 230 := p230
  let s231 := aluCpu s230 29 (get s230 29 &&& get s230 31)
  obtain ⟨b231,p231,w230⟩ := liftALU (i := ⟨230,by decide⟩) p230
    (retireAnd _ _ p230.core.agrees p230.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s230 (atIns a.preset 230) = s231 from rfl)
  have p231 : At a.preset e b231 s231 231 := p231
  let s232 := aluCpu s231 28 (get s231 28 &&& get s231 31)
  obtain ⟨b232,p232,w231⟩ := liftALU (i := ⟨231,by decide⟩) p231
    (retireAnd _ _ p231.core.agrees p231.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s231 (atIns a.preset 231) = s232 from rfl)
  have p232 : At a.preset e b232 s232 232 := p232
  let s233 := aluCpu s232 28 (get s232 28 + get s232 29)
  obtain ⟨b233,p233,w232⟩ := liftALU (i := ⟨232,by decide⟩) p232
    (retireAdd _ _ p232.core.agrees p232.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s232 (atIns a.preset 232) = s233 from rfl)
  have p233 : At a.preset e b233 s233 233 := p233
  let s234 := aluCpu s233 29 (get s233 28)
  obtain ⟨b234,p234,w233⟩ := liftALU (i := ⟨233,by decide⟩) p233
    (retireAddi _ _ p233.core.agrees p233.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s233 (atIns a.preset 233) = s234 from by change aluCpu s233 29 (get s233 28+0#64) = s234;rw [BitVec.add_zero])
  have p234 : At a.preset e b234 s234 234 := p234
  let s235 := aluCpu s234 29 (get s234 29 >>> 8)
  obtain ⟨b235,p235,w234⟩ := liftALU (i := ⟨234,by decide⟩) p234
    (retireSrl _ _ p234.core.agrees p234.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s234 (atIns a.preset 234) = s235 from rfl)
  have p235 : At a.preset e b235 s235 235 := p235
  let s236 := aluCpu s235 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b236,p236,w235⟩ := loadWord he ha (i := ⟨235,by decide⟩) p235 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p236 : At a.preset e b236 s236 236 := p236
  let s237 := aluCpu s236 29 (get s236 29 &&& get s236 31)
  obtain ⟨b237,p237,w236⟩ := liftALU (i := ⟨236,by decide⟩) p236
    (retireAnd _ _ p236.core.agrees p236.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s236 (atIns a.preset 236) = s237 from rfl)
  have p237 : At a.preset e b237 s237 237 := p237
  let s238 := aluCpu s237 28 (get s237 28 &&& get s237 31)
  obtain ⟨b238,p238,w237⟩ := liftALU (i := ⟨237,by decide⟩) p237
    (retireAnd _ _ p237.core.agrees p237.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s237 (atIns a.preset 237) = s238 from rfl)
  have p238 : At a.preset e b238 s238 238 := p238
  let s239 := aluCpu s238 28 (get s238 28 + get s238 29)
  obtain ⟨b239,p239,w238⟩ := liftALU (i := ⟨238,by decide⟩) p238
    (retireAdd _ _ p238.core.agrees p238.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s238 (atIns a.preset 238) = s239 from rfl)
  have p239 : At a.preset e b239 s239 239 := p239
  let s240 := aluCpu s239 6 (get s239 6 + get s239 28)
  obtain ⟨b240,p240,w239⟩ := liftALU (i := ⟨239,by decide⟩) p239
    (retireAdd _ _ p239.core.agrees p239.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s239 (atIns a.preset 239) = s240 from rfl)
  have p240 : At a.preset e b240 s240 240 := p240
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w227 w228) w229) w230) w231) w232) w233) w234) w235) w236) w237) w238) w239)
  refine ⟨b240,s240,p240,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s228,s229,s230,s231,s232,s233,s234,s235,s236,s237,s238,s239,s240,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
