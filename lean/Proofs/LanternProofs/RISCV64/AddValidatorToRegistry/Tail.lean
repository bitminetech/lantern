import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Constructor

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

def endLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  lantern_get_validator_from_deposit.footprint (enter e e.sail e.cpu a) m a.deposit

theorem sameLog (he : Entry m a) (h : Ready e (profile a) 244 u s)
    (bank : Bank m a 9 s.mem) :
    lantern_get_validator_from_deposit.footprint (enter e u s a) s.mem a.deposit = endLog e m a := by
  have sp : s.reg 2 = e.cpu.reg 2 := h.sp
  have hd := constructorEntry he bank.ok s.mem
  have tg := GetValidatorFromDeposit.sameTag hd (m':=m) (bank.input he)
  have am := GetValidatorFromDeposit.sameAmount hd (m':=m) (bank.input he)
  simp only [endLog,lantern_get_validator_from_deposit.footprint,lantern_get_validator_from_deposit.minLog,lantern_get_validator_from_deposit.applyLog,lantern_get_validator_from_deposit.copyLog,lantern_get_validator_from_deposit.tailLog,
    lantern_get_validator_from_deposit.readLog,lantern_get_validator_from_deposit.writeLog,lantern_get_validator_from_deposit.quiet,lantern_get_validator_from_deposit.pcAt,enter,sp,GetValidatorFromDeposit.units,
    GetValidatorFromDeposit.limit,tg,am]
  rfl

theorem constructorRun (he : Entry m a) (ha : admitted e m a)
    (h : Ready e (profile a) 244 u s) (saved : Held e s)
    (bank : Bank m a 9 s.mem)
    (key : s.reg 10 = addr a.key) (cred : s.reg 11 = addr a.credentials)
    (amt : s.reg 12 = addr a.amount) (dst : s.reg 13 = addr (vhEnd a)) :
    ∃ f : Final, Walk u s f.sail f.cpu (endLog e m a) ∧ Returned e f ∧
      SystemRegistersAgree u f.sail ∧ (f.cpu.reg 10).toNat = 0 ∧ Success m a f.cpu.mem := by
  have ok := enterOK he ha h saved bank key cred amt dst
  obtain ⟨out⟩ := lantern_get_validator_from_deposit.replay _ _ _ ok (constructorEntry he bank.ok _)
  obtain ⟨⟨pc,regs⟩,sys⟩ := out.returnAbi
  refine ⟨out.final,?_,⟨pc.trans (saved 1 (by simp) (by decide)),?_⟩,sys,
    bank.finish he _ ⟨out.written,out.frame⟩⟩
  · rw [← sameLog he h bank];exact out.walk
  · intro j hj
    refine (regs j hj).trans ?_
    by_cases sp : j = 2
    · subst j;exact h.sp
    exact saved j (List.mem_cons_of_mem 1 hj) sp

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
