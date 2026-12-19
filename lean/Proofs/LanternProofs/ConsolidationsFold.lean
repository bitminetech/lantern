import LanternProofs.ConsolidationsPass

namespace Lantern.Proofs.ProcessPendingConsolidations

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open EthLib.Consensus (Validator PendingConsolidation TransitionError AccessorError getCurrentEpoch
  getBalance getValidator decreaseBalance increaseBalance liftArith liftAccessor
  passPendingConsolidations processPendingConsolidations)
open EthLib.Base.Uint64 (toNat_saturatingSub ofNatChecked addChecked subChecked)
open GetEligibleValidatorIndices (item)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {s : Pre a} {xs ys : Array UInt64} {err : Nat} {p n i j k : Nat}


theorem walk (he : Entry m a) (hist : Pass a i xs k ys err) (size : xs.size = a.validators)
    (hv : s.validators.data = a.items) (hb : s.balances.data = xs)
    (ep : UInt64) (next : ep.toNat = following a) :
    WalkResult (a:=a) s i k ys err (passPendingConsolidations ep s (rest a i)) := by
  induction hist generalizing s with
  | done =>
    rw [show rest a a.count = [] by simp [rest,Args.count],passPendingConsolidations]
    exact doneStep hb
  | stop hi no waitFor =>
    rw [step he hi size hv hb ep next,ite_eq_right (by simp [no]),ite_eq_left waitFor]
    exact doneStep hb
  | skip hi sl tail ih =>
    rw [step he hi size hv hb ep next,ite_eq_left sl]
    exact followed (bs:=s.balances) (range tail).1 (ih size hv hb)
  | @same i xs k ys err hi no due eq tail ih =>

    rw [step he hi size hv hb ep next,ite_eq_right (by simp [no]),ite_eq_right (Nat.not_lt.mpr due)]
    obtain ⟨bs,dec,chargedEq⟩ := lower he hi size hb
    have tgt : (request a i).targetIndex.toNat < (charged a i xs).size := by
      rw [charged,Array.size_setIfInBounds,size]
      exact (he.indices i hi).2
    let d : Pre a := { s with balances := bs }
    have db : d.balances.data = charged a i xs := chargedEq
    rw [dec]
    simp only [liftAccessor,Except.mapError,bind,Except.bind]

    have slt : src a i < xs.size := by rw [size];exact (he.indices i hi).1
    have val : bal (charged a i xs) (request a i).targetIndex.toNat + (amount a i xs).toNat = bal xs (src a i) := by
      change bal _ (dst a i) + _ = _
      rw [← eq,restore _ _ _ slt]
    obtain ⟨bs',inc,back⟩ := raiseOk (v:=amount a i xs) db tgt (by rw [val];exact balLt ..)
    rw [val] at back
    change bs'.data = (charged a i xs).setIfInBounds (dst a i) _ at back
    rw [← eq,cancel slt] at back
    unfold d at inc
    rw [inc]
    exact followed (bs:=bs') (range tail).1 (ih (s:={ s with balances := bs' }) size hv back)
  | @move i xs k ys err hi no due ne ok tail ih =>

    rw [step he hi size hv hb ep next,ite_eq_right (by simp [no]),ite_eq_right (Nat.not_lt.mpr due)]
    obtain ⟨bs,dec,chargedEq⟩ := lower he hi size hb
    have tgt : (request a i).targetIndex.toNat < (charged a i xs).size := by
      rw [charged,Array.size_setIfInBounds,size]
      exact (he.indices i hi).2
    let d : Pre a := { s with balances := bs }
    have db : d.balances.data = charged a i xs := chargedEq
    rw [dec]
    simp only [liftAccessor,Except.mapError,bind,Except.bind]

    obtain ⟨bs',inc,h⟩ := raiseOk (v:=amount a i xs) db tgt ((other ne).symm ▸ ok)
    have new : bs'.data = transferred a i xs := by
      rw [h]
      unfold transferred
      rw [← other ne]
      rfl
    unfold d at inc
    rw [inc]
    exact followed (bs:=bs') (range tail).1 (ih (s:={ s with balances := bs' }) (by rw [sizeTransfer,size]) hv new)
  | @overflow i xs hi no due ne bad =>

    rw [step he hi size hv hb ep next,ite_eq_right (by simp [no]),ite_eq_right (Nat.not_lt.mpr due)]
    obtain ⟨bs,dec,chargedEq⟩ := lower he hi size hb
    have tgt : (request a i).targetIndex.toNat < (charged a i xs).size := by
      rw [charged,Array.size_setIfInBounds,size]
      exact (he.indices i hi).2
    let d : Pre a := { s with balances := bs }
    have db : d.balances.data = charged a i xs := chargedEq
    rw [dec]
    simp only [liftAccessor,Except.mapError,bind,Except.bind]

    have inc := raiseBad (v:=amount a i xs) db tgt ((other ne).symm ▸ bad)
    unfold d at inc
    rw [inc]
    rfl

end Lantern.Proofs.ProcessPendingConsolidations
