import LanternProofs.RISCV64.lantern_validator_room.Current

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_validator_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ValidatorRoom

set_option maxHeartbeats 4000000

def inactivityTrace (e : Env) (a : Args) :=
  [readEvent e 44 (a.view+96),
   readEvent e 45 (a.view+112),
   quietEvent e 46,
   quietEvent e 47,
   readEvent e 48 (a.view+104),
   quietEvent e 49,
   quietEvent e 50,
   quietEvent e 51,
   quietEvent e 52,
   quietEvent e 53,
   quietEvent e 54,
   quietEvent e 55,
   quietEvent e 56]

theorem doInactivity {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b44 : SailMachine} {s44 : CPU}
    (p44 : At a.preset e b44 s44 44)
    (hi : get s44 6 = test4 ref a) :
    ∃ b t, At a.preset e b t 57 ∧
      get t 6 = addr (Lantern.Reference.ValidatorRoom.ref ref a) ∧
      Fragment e b44 s44 b t (inactivityTrace e a) := by
  let s45 := aluCpu s44 29 (addr (u64At ref (a.view+96)))
  obtain ⟨b45,p45,w44⟩ := loadWord he ha (i := ⟨44,by decide⟩) p44 29 96 96 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 96) (by decide) hj) (by decide)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 28 (addr (u64At ref (a.view+112)))
  obtain ⟨b46,p46,w45⟩ := loadWord he ha (i := ⟨45,by decide⟩) p45 28 112 112 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 112) (by decide) hj) (by decide)
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 28 (get s46 28 - get s46 29)
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireSub _ _ p46.core.agrees p46.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from rfl)
  have p47 : At a.preset e b47 s47 47 := p47
  let s48 := aluCpu s47 28 (get s47 28 >>> 3)
  obtain ⟨b48,p48,w47⟩ := liftALU (i := ⟨47,by decide⟩) p47
    (retireSrl _ _ p47.core.agrees p47.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s47 (atIns a.preset 47) = s48 from rfl)
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 29 (addr (u64At ref (a.view+104)))
  obtain ⟨b49,p49,w48⟩ := loadWord he ha (i := ⟨48,by decide⟩) p48 29 104 104 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 104) (by decide) hj) (by decide)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 28 (get s49 28 - get s49 29)
  obtain ⟨b50,p50,w49⟩ := liftALU (i := ⟨49,by decide⟩) p49
    (retireSub _ _ p49.core.agrees p49.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s49 (atIns a.preset 49) = s50 from rfl)
  have p50 : At a.preset e b50 s50 50 := p50
  let s51 := aluCpu s50 29 (get s50 6)
  obtain ⟨b51,p51,w50⟩ := liftALU (i := ⟨50,by decide⟩) p50
    (retireAddi _ _ p50.core.agrees p50.core.board 29 6 0) rfl rfl 29 _ (by decide)
    (show cpuStep s50 (atIns a.preset 50) = s51 from by change aluCpu s50 29 (get s50 6+0#64) = s51;rw [BitVec.add_zero])
  have p51 : At a.preset e b51 s51 51 := p51
  let s52 := aluCpu s51 29 (get s51 29 - get s51 28)
  obtain ⟨b52,p52,w51⟩ := liftALU (i := ⟨51,by decide⟩) p51
    (retireSub _ _ p51.core.agrees p51.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s51 (atIns a.preset 51) = s52 from rfl)
  have p52 : At a.preset e b52 s52 52 := p52
  let s53 := aluCpu s52 28 (get s52 28 ||| get s52 29)
  obtain ⟨b53,p53,w52⟩ := liftALU (i := ⟨52,by decide⟩) p52
    (retireOr _ _ p52.core.agrees p52.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s52 (atIns a.preset 52) = s53 from rfl)
  have p53 : At a.preset e b53 s53 53 := p53
  let s54 := aluCpu s53 28 (get s53 28 >>> 63)
  obtain ⟨b54,p54,w53⟩ := liftALU (i := ⟨53,by decide⟩) p53
    (retireSrl _ _ p53.core.agrees p53.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s53 (atIns a.preset 53) = s54 from rfl)
  have p54 : At a.preset e b54 s54 54 := p54
  let s55 := aluCpu s54 28 (get s54 28 - 1)
  obtain ⟨b55,p55,w54⟩ := liftALU (i := ⟨54,by decide⟩) p54
    (retireAddi _ _ p54.core.agrees p54.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s54 (atIns a.preset 54) = s55 from by change aluCpu s54 28 (get s54 28+(-1#64)) = s55;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p55 : At a.preset e b55 s55 55 := p55
  let s56 := aluCpu s55 29 (get s55 29 &&& get s55 28)
  obtain ⟨b56,p56,w55⟩ := liftALU (i := ⟨55,by decide⟩) p55
    (retireAnd _ _ p55.core.agrees p55.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s55 (atIns a.preset 55) = s56 from rfl)
  have p56 : At a.preset e b56 s56 56 := p56
  let s57 := aluCpu s56 6 (get s56 6 - get s56 29)
  obtain ⟨b57,p57,w56⟩ := liftALU (i := ⟨56,by decide⟩) p56
    (retireSub _ _ p56.core.agrees p56.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s56 (atIns a.preset 56) = s57 from rfl)
  have p57 : At a.preset e b57 s57 57 := p57
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w44 w45) w46) w47) w48) w49) w50) w51) w52) w53) w54) w55) w56)
  refine ⟨b57,s57,p57,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,hi,test5,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.RISCV64.lantern_validator_room
