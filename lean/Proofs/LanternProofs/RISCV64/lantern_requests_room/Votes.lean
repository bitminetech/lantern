import LanternProofs.RISCV64.lantern_requests_room.Consolidations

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

def votesTrace (e : Env) (a : Args) :=
  [readEvent e 40 (a.view+56),
   readEvent e 41 (a.view+72),
   quietEvent e 42,
   quietEvent e 43,
   readEvent e 44 (a.view+64),
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49,
   quietEvent e 50,
   quietEvent e 51]

theorem doVotes {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b40 : SailMachine} {s40 : CPU}
    (p40 : At a.preset e b40 s40 40)
    (hi : get s40 6 = test3 ref a) :
    ∃ b t, At a.preset e b t 52 ∧
      get t 6 = addr (Lantern.Reference.RequestsRoom.ref ref a) ∧
      Fragment e b40 s40 b t (votesTrace e a) := by
  let s41 := aluCpu s40 29 (addr (u64At ref (a.view+56)))
  obtain ⟨b41,p41,w40⟩ := loadWord he ha (i := ⟨40,by decide⟩) p40 29 56 56 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 56) (by decide) hj) (by decide)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 28 (addr (u64At ref (a.view+72)))
  obtain ⟨b42,p42,w41⟩ := loadWord he ha (i := ⟨41,by decide⟩) p41 28 72 72 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 72) (by decide) hj) (by decide)
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 28 (get s42 28 - get s42 29)
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireSub _ _ p42.core.agrees p42.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 28 (get s43 28 >>> 3)
  obtain ⟨b44,p44,w43⟩ := liftALU (i := ⟨43,by decide⟩) p43
    (retireSrl _ _ p43.core.agrees p43.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s43 (atIns a.preset 43) = s44 from rfl)
  have p44 : At a.preset e b44 s44 44 := p44
  let s45 := aluCpu s44 30 (addr (u64At ref (a.view+64)))
  obtain ⟨b45,p45,w44⟩ := loadWord he ha (i := ⟨44,by decide⟩) p44 30 64 64 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 64) (by decide) hj) (by decide)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 30 (get s45 30 + 1)
  obtain ⟨b46,p46,w45⟩ := liftALU (i := ⟨45,by decide⟩) p45
    (retireAddi _ _ p45.core.agrees p45.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s45 (atIns a.preset 45) = s46 from rfl)
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 29 (get s46 30)
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireAddi _ _ p46.core.agrees p46.core.board 29 30 0) rfl rfl 29 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from by change aluCpu s46 29 (get s46 30+0#64) = s47;rw [BitVec.add_zero])
  have p47 : At a.preset e b47 s47 47 := p47
  let s48 := aluCpu s47 30 (get s47 30 <<< 3)
  obtain ⟨b48,p48,w47⟩ := liftALU (i := ⟨47,by decide⟩) p47
    (retireSll _ _ p47.core.agrees p47.core.board 30 30 3) rfl rfl 30 _ (by decide)
    (show cpuStep s47 (atIns a.preset 47) = s48 from rfl)
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 30 (get s48 30 + get s48 29)
  obtain ⟨b49,p49,w48⟩ := liftALU (i := ⟨48,by decide⟩) p48
    (retireAdd _ _ p48.core.agrees p48.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s48 (atIns a.preset 48) = s49 from rfl)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 28 (get s49 28 - get s49 30)
  obtain ⟨b50,p50,w49⟩ := liftALU (i := ⟨49,by decide⟩) p49
    (retireSub _ _ p49.core.agrees p49.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s49 (atIns a.preset 49) = s50 from rfl)
  have p50 : At a.preset e b50 s50 50 := p50
  let s51 := aluCpu s50 6 (get s50 6 ||| get s50 28)
  obtain ⟨b51,p51,w50⟩ := liftALU (i := ⟨50,by decide⟩) p50
    (retireOr _ _ p50.core.agrees p50.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s50 (atIns a.preset 50) = s51 from rfl)
  have p51 : At a.preset e b51 s51 51 := p51
  let s52 := aluCpu s51 6 (get s51 6 >>> 63)
  obtain ⟨b52,p52,w51⟩ := liftALU (i := ⟨51,by decide⟩) p51
    (retireSrl _ _ p51.core.agrees p51.core.board 6 6 63) rfl rfl 6 _ (by decide)
    (show cpuStep s51 (atIns a.preset 51) = s52 from rfl)
  have p52 : At a.preset e b52 s52 52 := p52
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w40 w41) w42) w43) w44) w45) w46) w47) w48) w49) w50) w51)
  refine ⟨b52,s52,p52,?_,all⟩
  · rw [← status he]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,hi,test4,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_requests_room
