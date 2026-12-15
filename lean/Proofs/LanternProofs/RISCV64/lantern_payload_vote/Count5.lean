import LanternProofs.RISCV64.lantern_payload_vote.Group5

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

def count5Trace (e : Env) (a : Args) :=
  [quietEvent e 167,
   quietEvent e 168,
   readEvent e 169 (a.view+16),
   quietEvent e 170,
   quietEvent e 171,
   quietEvent e 172,
   quietEvent e 173,
   quietEvent e 174,
   readEvent e 175 (a.view+24),
   quietEvent e 176,
   quietEvent e 177,
   quietEvent e 178,
   quietEvent e 179]

theorem doCount5 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b167 : SailMachine} {s167 : CPU}
    (p167 : At a.preset e b167 s167 167)
    (hb : get s167 28 = nibbles (matching ref a 5))
    (hi : get s167 6 = accumulate ref a 5) :
    ∃ b t, At a.preset e b t 180 ∧
      get t 6 = accumulate ref a 6 ∧
      Fragment e b167 s167 b t (count5Trace e a) := by
  let s168 := aluCpu s167 29 (get s167 28)
  obtain ⟨b168,p168,w167⟩ := liftALU (i := ⟨167,by decide⟩) p167
    (retireAddi _ _ p167.core.agrees p167.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s167 (atIns a.preset 167) = s168 from by change aluCpu s167 29 (get s167 28+0#64) = s168;rw [BitVec.add_zero])
  have p168 : At a.preset e b168 s168 168 := p168
  let s169 := aluCpu s168 29 (get s168 29 >>> 4)
  obtain ⟨b169,p169,w168⟩ := liftALU (i := ⟨168,by decide⟩) p168
    (retireSrl _ _ p168.core.agrees p168.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s168 (atIns a.preset 168) = s169 from rfl)
  have p169 : At a.preset e b169 s169 169 := p169
  let s170 := aluCpu s169 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b170,p170,w169⟩ := loadWord he ha (i := ⟨169,by decide⟩) p169 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p170 : At a.preset e b170 s170 170 := p170
  let s171 := aluCpu s170 29 (get s170 29 &&& get s170 31)
  obtain ⟨b171,p171,w170⟩ := liftALU (i := ⟨170,by decide⟩) p170
    (retireAnd _ _ p170.core.agrees p170.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s170 (atIns a.preset 170) = s171 from rfl)
  have p171 : At a.preset e b171 s171 171 := p171
  let s172 := aluCpu s171 28 (get s171 28 &&& get s171 31)
  obtain ⟨b172,p172,w171⟩ := liftALU (i := ⟨171,by decide⟩) p171
    (retireAnd _ _ p171.core.agrees p171.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s171 (atIns a.preset 171) = s172 from rfl)
  have p172 : At a.preset e b172 s172 172 := p172
  let s173 := aluCpu s172 28 (get s172 28 + get s172 29)
  obtain ⟨b173,p173,w172⟩ := liftALU (i := ⟨172,by decide⟩) p172
    (retireAdd _ _ p172.core.agrees p172.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s172 (atIns a.preset 172) = s173 from rfl)
  have p173 : At a.preset e b173 s173 173 := p173
  let s174 := aluCpu s173 29 (get s173 28)
  obtain ⟨b174,p174,w173⟩ := liftALU (i := ⟨173,by decide⟩) p173
    (retireAddi _ _ p173.core.agrees p173.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s173 (atIns a.preset 173) = s174 from by change aluCpu s173 29 (get s173 28+0#64) = s174;rw [BitVec.add_zero])
  have p174 : At a.preset e b174 s174 174 := p174
  let s175 := aluCpu s174 29 (get s174 29 >>> 8)
  obtain ⟨b175,p175,w174⟩ := liftALU (i := ⟨174,by decide⟩) p174
    (retireSrl _ _ p174.core.agrees p174.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s174 (atIns a.preset 174) = s175 from rfl)
  have p175 : At a.preset e b175 s175 175 := p175
  let s176 := aluCpu s175 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b176,p176,w175⟩ := loadWord he ha (i := ⟨175,by decide⟩) p175 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p176 : At a.preset e b176 s176 176 := p176
  let s177 := aluCpu s176 29 (get s176 29 &&& get s176 31)
  obtain ⟨b177,p177,w176⟩ := liftALU (i := ⟨176,by decide⟩) p176
    (retireAnd _ _ p176.core.agrees p176.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s176 (atIns a.preset 176) = s177 from rfl)
  have p177 : At a.preset e b177 s177 177 := p177
  let s178 := aluCpu s177 28 (get s177 28 &&& get s177 31)
  obtain ⟨b178,p178,w177⟩ := liftALU (i := ⟨177,by decide⟩) p177
    (retireAnd _ _ p177.core.agrees p177.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s177 (atIns a.preset 177) = s178 from rfl)
  have p178 : At a.preset e b178 s178 178 := p178
  let s179 := aluCpu s178 28 (get s178 28 + get s178 29)
  obtain ⟨b179,p179,w178⟩ := liftALU (i := ⟨178,by decide⟩) p178
    (retireAdd _ _ p178.core.agrees p178.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s178 (atIns a.preset 178) = s179 from rfl)
  have p179 : At a.preset e b179 s179 179 := p179
  let s180 := aluCpu s179 6 (get s179 6 + get s179 28)
  obtain ⟨b180,p180,w179⟩ := liftALU (i := ⟨179,by decide⟩) p179
    (retireAdd _ _ p179.core.agrees p179.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s179 (atIns a.preset 179) = s180 from rfl)
  have p180 : At a.preset e b180 s180 180 := p180
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w167 w168) w169) w170) w171) w172) w173) w174) w175) w176) w177) w178) w179)
  refine ⟨b180,s180,p180,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s168,s169,s170,s171,s172,s173,s174,s175,s176,s177,s178,s179,s180,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
