import LanternProofs.RISCV64.lantern_payload_vote.Sum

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

def verdictTrace (e : Env) (a : Args) :=
  [readEvent e 248 (a.view+48),
   quietEvent e 249,
   quietEvent e 250,
   readEvent e 251 (a.view+32),
   quietEvent e 252,
   quietEvent e 253,
   readEvent e 254 (a.view+40),
   quietEvent e 255,
   quietEvent e 256,
   quietEvent e 257]

theorem doVerdict {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b248 : SailMachine} {s248 : CPU}
    (p248 : At a.preset e b248 s248 248)
    (hi : get s248 6 = collapse (accumulate ref a 8)) :
    ∃ b t, At a.preset e b t 258 ∧
      get t 6 = addr (Lantern.Reference.PayloadVote.ref ref a) ∧
      Fragment e b248 s248 b t (verdictTrace e a) := by
  let s249 := aluCpu s248 28 (addr (u64At ref (a.view+48)))
  obtain ⟨b249,p249,w248⟩ := loadWord he ha (i := ⟨248,by decide⟩) p248 28 48 48 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 48) (by decide) hj) (by decide)
  have p249 : At a.preset e b249 s249 249 := p249
  let s250 := aluCpu s249 28 (get s249 28 - get s249 6)
  obtain ⟨b250,p250,w249⟩ := liftALU (i := ⟨249,by decide⟩) p249
    (retireSub _ _ p249.core.agrees p249.core.board 28 28 6) rfl rfl 28 _ (by decide)
    (show cpuStep s249 (atIns a.preset 249) = s250 from rfl)
  have p250 : At a.preset e b250 s250 250 := p250
  let s251 := aluCpu s250 28 (get s250 28 >>> 63)
  obtain ⟨b251,p251,w250⟩ := liftALU (i := ⟨250,by decide⟩) p250
    (retireSrl _ _ p250.core.agrees p250.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s250 (atIns a.preset 250) = s251 from rfl)
  have p251 : At a.preset e b251 s251 251 := p251
  let s252 := aluCpu s251 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b252,p252,w251⟩ := loadWord he ha (i := ⟨251,by decide⟩) p251 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p252 : At a.preset e b252 s252 252 := p252
  let s253 := aluCpu s252 29 (get s252 29 >>> 63)
  obtain ⟨b253,p253,w252⟩ := liftALU (i := ⟨252,by decide⟩) p252
    (retireSrl _ _ p252.core.agrees p252.core.board 29 29 63) rfl rfl 29 _ (by decide)
    (show cpuStep s252 (atIns a.preset 252) = s253 from rfl)
  have p253 : At a.preset e b253 s253 253 := p253
  let s254 := aluCpu s253 28 (get s253 28 ^^^ get s253 29)
  obtain ⟨b254,p254,w253⟩ := liftALU (i := ⟨253,by decide⟩) p253
    (retireXor _ _ p253.core.agrees p253.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s253 (atIns a.preset 253) = s254 from rfl)
  have p254 : At a.preset e b254 s254 254 := p254
  let s255 := aluCpu s254 31 (addr (u64At ref (a.view+40)))
  obtain ⟨b255,p255,w254⟩ := loadWord he ha (i := ⟨254,by decide⟩) p254 31 40 40 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 40) (by decide) hj) (by decide)
  have p255 : At a.preset e b255 s255 255 := p255
  let s256 := aluCpu s255 28 (get s255 28 &&& get s255 31)
  obtain ⟨b256,p256,w255⟩ := liftALU (i := ⟨255,by decide⟩) p255
    (retireAnd _ _ p255.core.agrees p255.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s255 (atIns a.preset 255) = s256 from rfl)
  have p256 : At a.preset e b256 s256 256 := p256
  let s257 := aluCpu s256 28 (get s256 28 ^^^ get s256 29)
  obtain ⟨b257,p257,w256⟩ := liftALU (i := ⟨256,by decide⟩) p256
    (retireXor _ _ p256.core.agrees p256.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s256 (atIns a.preset 256) = s257 from rfl)
  have p257 : At a.preset e b257 s257 257 := p257
  let s258 := aluCpu s257 6 (get s257 28)
  obtain ⟨b258,p258,w257⟩ := liftALU (i := ⟨257,by decide⟩) p257
    (retireAddi _ _ p257.core.agrees p257.core.board 6 28 0) rfl rfl 6 _ (by decide)
    (show cpuStep s257 (atIns a.preset 257) = s258 from by change aluCpu s257 6 (get s257 28+0#64) = s258;rw [BitVec.add_zero])
  have p258 : At a.preset e b258 s258 258 := p258
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w248 w249) w250) w251) w252) w253) w254) w255) w256) w257)
  refine ⟨b258,s258,p258,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s249,s250,s251,s252,s253,s254,s255,s256,s257,s258,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,outcome] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
