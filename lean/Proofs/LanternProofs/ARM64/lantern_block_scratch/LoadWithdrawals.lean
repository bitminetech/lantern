import LanternProofs.ARM64.lantern_block_scratch.Attest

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

def loadwithdrawalsTrace (e : Env) (a : Args) :=
  [readEvent e 24 (a.view+24)]

theorem doLoadWithdrawals {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s24 : State}
    (p24 : At e s24 24)
    (hi : get s24 10 = test1 m a) :
    ∃ t, At e t 25 ∧
      get t 10 = test1 m a ∧
      get t 12 = addr (field m a 24) ∧
      Fragment e s24 t (loadwithdrawalsTrace e a) := by
  let s25 := (put s24 12 (addr (u64At m (a.view+24)))).advancePC
  have p25 : At e s25 25 := (p24.write (d := 12) (by decide) _).next
  have w24 := readWordStep (i := ⟨24,by decide⟩) ha p24 (reg := 12) (off := 24) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  have all := w24
  refine ⟨s25,p25,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s25,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
