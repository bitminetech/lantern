import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Constructor

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

def endLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  lantern_get_validator_from_deposit.footprint (enter e e.state a) m a.deposit

theorem moveWalk (ha : admitted e m a) {f : State} {log : List Event} {d : Nat}
    (w : DWalk (enter e s a).prog (enter e s a).mkEvent d t f log) :
    DWalk e.prog e.mkEvent d t f log := by
  rw [ha.1.prog,ha.1.mkEvent]
  induction w with
  | last hr fetched ret alive => exact .last hr fetched ret alive
  | step hr fetched inner _ ih => exact .step hr fetched inner ih

theorem constructorRun (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 66 s) (bank : Bank m a 9 s.mem.read8)
    (key : get s 0 = addr a.key) (cred : get s 1 = addr a.credentials)
    (amt : get s 2 = addr a.amount) (dst : get s 3 = addr (vhEnd a)) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (endLog e m a) ∧ Returned e f ∧
      (get f 0).toNat = 0 ∧ Success m a f.mem.read8 := by
  have ok := enterOK he ha h bank key cred amt dst
  obtain ⟨f,w,ret,post⟩ := lantern_get_validator_from_deposit.execution _ _ _ (constructorEntry he bank.ok _) ok
  have log : lantern_get_validator_from_deposit.footprint (enter e s a) s.mem.read8 a.deposit = endLog e m a := by
    simp only [endLog,lantern_get_validator_from_deposit.footprint,lantern_get_validator_from_deposit.copyLog,lantern_get_validator_from_deposit.tailLog,lantern_get_validator_from_deposit.readLog,lantern_get_validator_from_deposit.writeLog,
      lantern_get_validator_from_deposit.tagLog,lantern_get_validator_from_deposit.quiet,pcAt,enter,h.sp]
  rw [log] at w
  obtain ⟨pc,sp,save,res⟩ := ret.1.1
  refine ⟨f,moveWalk ha w,⟨pc.trans (h.saved 30 (by decide) (by decide)),sp.trans h.sp,
    fun j lo hi => (save j lo hi).trans (h.saved j (by omega) (by omega)),
    res.trans (h.saved 18 (by decide) (by decide))⟩,bank.finish he _ post⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
