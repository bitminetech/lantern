import LanternProofs.RISCV64.lantern_payload_vote.Group6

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

def count6Trace (e : Env) (a : Args) :=
  [quietEvent e 197,
   quietEvent e 198,
   readEvent e 199 (a.view+16),
   quietEvent e 200,
   quietEvent e 201,
   quietEvent e 202,
   quietEvent e 203,
   quietEvent e 204,
   readEvent e 205 (a.view+24),
   quietEvent e 206,
   quietEvent e 207,
   quietEvent e 208,
   quietEvent e 209]

theorem doCount6 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b197 : SailMachine} {s197 : CPU}
    (p197 : At a.preset e b197 s197 197)
    (hb : get s197 28 = nibbles (matching ref a 6))
    (hi : get s197 6 = accumulate ref a 6) :
    ∃ b t, At a.preset e b t 210 ∧
      get t 6 = accumulate ref a 7 ∧
      Fragment e b197 s197 b t (count6Trace e a) := by
  let s198 := aluCpu s197 29 (get s197 28)
  obtain ⟨b198,p198,w197⟩ := liftALU (i := ⟨197,by decide⟩) p197
    (retireAddi _ _ p197.core.agrees p197.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s197 (atIns a.preset 197) = s198 from by change aluCpu s197 29 (get s197 28+0#64) = s198;rw [BitVec.add_zero])
  have p198 : At a.preset e b198 s198 198 := p198
  let s199 := aluCpu s198 29 (get s198 29 >>> 4)
  obtain ⟨b199,p199,w198⟩ := liftALU (i := ⟨198,by decide⟩) p198
    (retireSrl _ _ p198.core.agrees p198.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s198 (atIns a.preset 198) = s199 from rfl)
  have p199 : At a.preset e b199 s199 199 := p199
  let s200 := aluCpu s199 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b200,p200,w199⟩ := loadWord he ha (i := ⟨199,by decide⟩) p199 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p200 : At a.preset e b200 s200 200 := p200
  let s201 := aluCpu s200 29 (get s200 29 &&& get s200 31)
  obtain ⟨b201,p201,w200⟩ := liftALU (i := ⟨200,by decide⟩) p200
    (retireAnd _ _ p200.core.agrees p200.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s200 (atIns a.preset 200) = s201 from rfl)
  have p201 : At a.preset e b201 s201 201 := p201
  let s202 := aluCpu s201 28 (get s201 28 &&& get s201 31)
  obtain ⟨b202,p202,w201⟩ := liftALU (i := ⟨201,by decide⟩) p201
    (retireAnd _ _ p201.core.agrees p201.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s201 (atIns a.preset 201) = s202 from rfl)
  have p202 : At a.preset e b202 s202 202 := p202
  let s203 := aluCpu s202 28 (get s202 28 + get s202 29)
  obtain ⟨b203,p203,w202⟩ := liftALU (i := ⟨202,by decide⟩) p202
    (retireAdd _ _ p202.core.agrees p202.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s202 (atIns a.preset 202) = s203 from rfl)
  have p203 : At a.preset e b203 s203 203 := p203
  let s204 := aluCpu s203 29 (get s203 28)
  obtain ⟨b204,p204,w203⟩ := liftALU (i := ⟨203,by decide⟩) p203
    (retireAddi _ _ p203.core.agrees p203.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s203 (atIns a.preset 203) = s204 from by change aluCpu s203 29 (get s203 28+0#64) = s204;rw [BitVec.add_zero])
  have p204 : At a.preset e b204 s204 204 := p204
  let s205 := aluCpu s204 29 (get s204 29 >>> 8)
  obtain ⟨b205,p205,w204⟩ := liftALU (i := ⟨204,by decide⟩) p204
    (retireSrl _ _ p204.core.agrees p204.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s204 (atIns a.preset 204) = s205 from rfl)
  have p205 : At a.preset e b205 s205 205 := p205
  let s206 := aluCpu s205 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b206,p206,w205⟩ := loadWord he ha (i := ⟨205,by decide⟩) p205 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p206 : At a.preset e b206 s206 206 := p206
  let s207 := aluCpu s206 29 (get s206 29 &&& get s206 31)
  obtain ⟨b207,p207,w206⟩ := liftALU (i := ⟨206,by decide⟩) p206
    (retireAnd _ _ p206.core.agrees p206.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s206 (atIns a.preset 206) = s207 from rfl)
  have p207 : At a.preset e b207 s207 207 := p207
  let s208 := aluCpu s207 28 (get s207 28 &&& get s207 31)
  obtain ⟨b208,p208,w207⟩ := liftALU (i := ⟨207,by decide⟩) p207
    (retireAnd _ _ p207.core.agrees p207.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s207 (atIns a.preset 207) = s208 from rfl)
  have p208 : At a.preset e b208 s208 208 := p208
  let s209 := aluCpu s208 28 (get s208 28 + get s208 29)
  obtain ⟨b209,p209,w208⟩ := liftALU (i := ⟨208,by decide⟩) p208
    (retireAdd _ _ p208.core.agrees p208.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s208 (atIns a.preset 208) = s209 from rfl)
  have p209 : At a.preset e b209 s209 209 := p209
  let s210 := aluCpu s209 6 (get s209 6 + get s209 28)
  obtain ⟨b210,p210,w209⟩ := liftALU (i := ⟨209,by decide⟩) p209
    (retireAdd _ _ p209.core.agrees p209.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s209 (atIns a.preset 209) = s210 from rfl)
  have p210 : At a.preset e b210 s210 210 := p210
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w197 w198) w199) w200) w201) w202) w203) w204) w205) w206) w207) w208) w209)
  refine ⟨b210,s210,p210,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s198,s199,s200,s201,s202,s203,s204,s205,s206,s207,s208,s209,s210,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
