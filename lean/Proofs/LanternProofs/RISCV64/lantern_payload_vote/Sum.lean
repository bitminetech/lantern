import LanternProofs.RISCV64.lantern_payload_vote.Count7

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

def sumTrace (e : Env) (_a : Args) :=
  [quietEvent e 240,
   quietEvent e 241,
   quietEvent e 242,
   quietEvent e 243,
   quietEvent e 244,
   quietEvent e 245,
   quietEvent e 246,
   quietEvent e 247]

theorem doSum {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (_he : Entry ref a) (_ha : admitted e ref a) {b240 : SailMachine} {s240 : CPU}
    (p240 : At a.preset e b240 s240 240)
    (hi : get s240 6 = accumulate ref a 8) :
    ∃ b t, At a.preset e b t 248 ∧
      get t 6 = collapse (accumulate ref a 8) ∧
      Fragment e b240 s240 b t (sumTrace e a) := by
  let s241 := aluCpu s240 28 (get s240 6)
  obtain ⟨b241,p241,w240⟩ := liftALU (i := ⟨240,by decide⟩) p240
    (retireAddi _ _ p240.core.agrees p240.core.board 28 6 0) rfl rfl 28 _ (by decide)
    (show cpuStep s240 (atIns a.preset 240) = s241 from by change aluCpu s240 28 (get s240 6+0#64) = s241;rw [BitVec.add_zero])
  have p241 : At a.preset e b241 s241 241 := p241
  let s242 := aluCpu s241 28 (get s241 28 >>> 32)
  obtain ⟨b242,p242,w241⟩ := liftALU (i := ⟨241,by decide⟩) p241
    (retireSrl _ _ p241.core.agrees p241.core.board 28 28 32) rfl rfl 28 _ (by decide)
    (show cpuStep s241 (atIns a.preset 241) = s242 from rfl)
  have p242 : At a.preset e b242 s242 242 := p242
  let s243 := aluCpu s242 6 (get s242 6 + get s242 28)
  obtain ⟨b243,p243,w242⟩ := liftALU (i := ⟨242,by decide⟩) p242
    (retireAdd _ _ p242.core.agrees p242.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s242 (atIns a.preset 242) = s243 from rfl)
  have p243 : At a.preset e b243 s243 243 := p243
  let s244 := aluCpu s243 28 (get s243 6)
  obtain ⟨b244,p244,w243⟩ := liftALU (i := ⟨243,by decide⟩) p243
    (retireAddi _ _ p243.core.agrees p243.core.board 28 6 0) rfl rfl 28 _ (by decide)
    (show cpuStep s243 (atIns a.preset 243) = s244 from by change aluCpu s243 28 (get s243 6+0#64) = s244;rw [BitVec.add_zero])
  have p244 : At a.preset e b244 s244 244 := p244
  let s245 := aluCpu s244 28 (get s244 28 >>> 16)
  obtain ⟨b245,p245,w244⟩ := liftALU (i := ⟨244,by decide⟩) p244
    (retireSrl _ _ p244.core.agrees p244.core.board 28 28 16) rfl rfl 28 _ (by decide)
    (show cpuStep s244 (atIns a.preset 244) = s245 from rfl)
  have p245 : At a.preset e b245 s245 245 := p245
  let s246 := aluCpu s245 6 (get s245 6 + get s245 28)
  obtain ⟨b246,p246,w245⟩ := liftALU (i := ⟨245,by decide⟩) p245
    (retireAdd _ _ p245.core.agrees p245.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s245 (atIns a.preset 245) = s246 from rfl)
  have p246 : At a.preset e b246 s246 246 := p246
  let s247 := aluCpu s246 6 (get s246 6 <<< 48)
  obtain ⟨b247,p247,w246⟩ := liftALU (i := ⟨246,by decide⟩) p246
    (retireSll _ _ p246.core.agrees p246.core.board 6 6 48) rfl rfl 6 _ (by decide)
    (show cpuStep s246 (atIns a.preset 246) = s247 from rfl)
  have p247 : At a.preset e b247 s247 247 := p247
  let s248 := aluCpu s247 6 (get s247 6 >>> 48)
  obtain ⟨b248,p248,w247⟩ := liftALU (i := ⟨247,by decide⟩) p247
    (retireSrl _ _ p247.core.agrees p247.core.board 6 6 48) rfl rfl 6 _ (by decide)
    (show cpuStep s247 (atIns a.preset 247) = s248 from rfl)
  have p248 : At a.preset e b248 s248 248 := p248
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w240 w241) w242) w243) w244) w245) w246) w247)
  refine ⟨b248,s248,p248,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s241,s242,s243,s244,s245,s246,s247,s248,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,collapse] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
