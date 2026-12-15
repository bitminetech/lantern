import LanternProofs.ARM64.lantern_block_scratch.Withdrawals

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

def loadpayloadTrace (e : Env) (a : Args) :=
  [readEvent e 39 (a.view+32)]

theorem doLoadPayload {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s39 : State}
    (p39 : At e s39 39)
    (hi : get s39 10 = test2 m a) :
    ∃ t, At e t 40 ∧
      get t 10 = test2 m a ∧
      get t 12 = addr (field m a 32) ∧
      Fragment e s39 t (loadpayloadTrace e a) := by
  let s40 := (put s39 12 (addr (u64At m (a.view+32)))).advancePC
  have p40 : At e s40 40 := (p39.write (d := 12) (by decide) _).next
  have w39 := readWordStep (i := ⟨39,by decide⟩) ha p39 (reg := 12) (off := 32) rfl
    (readPerm ha he.viewFits (by decide) (fun _ hp => hp))
  have all := w39
  refine ⟨s40,p40,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s40,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getPutSame,getPutOther,getNext,s40,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.ARM64.lantern_block_scratch
