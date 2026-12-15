import LanternProofs.ARM64.lantern_block_scratch.Payload

namespace Lantern.Proofs.ARM64.lantern_block_scratch

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def loadtransactionsTrace (e : Env) (a : Args) :=
  [readEvent e 54 (a.view+40),
   readEvent e 55 (a.view+48),
   quietEvent e 56]

theorem doLoadTransactions {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s54 : State}
    (p54 : At e s54 54)
    (hi : get s54 10 = test3 m a) :
    ∃ t, At e t 57 ∧
      get t 10 = test3 m a ∧
      get t 12 = addr (field m a 40) + addr (field m a 48) ∧
      Fragment e s54 t (loadtransactionsTrace e a) := by
  let s55 := (put s54 12 (addr (u64At m (a.view+40)))).advancePC
  have p55 : At e s55 55 := (p54.write (d := 12) (by decide) _).next
  have w54 := readWordStep (i := ⟨54,by decide⟩) ha p54 (reg := 12) (off := 40) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s56 := (put s55 13 (addr (u64At m (a.view+48)))).advancePC
  have p56 : At e s56 56 := (p55.write (d := 13) (by decide) _).next
  have w55 := readWordStep (i := ⟨55,by decide⟩) ha p55 (reg := 13) (off := 48) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  let s57 := (put s56 12 (get s56 12 + get s56 13)).advancePC
  have p57 : At e s57 57 := (p56.write (d := 12) (by decide) _).next
  have w56 := quietStep (i := ⟨56,by decide⟩) ha p56.frame p56.pc rfl rfl
    (show eval a.preset e.prog 56 s56 = s57 from addRegStep ..) ⟨rfl,rfl⟩
  have all := (fragmentAppend (fragmentAppend w54 w55) w56)
  refine ⟨s57,p57,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s55,s56,s57,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s55,s56,s57,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
