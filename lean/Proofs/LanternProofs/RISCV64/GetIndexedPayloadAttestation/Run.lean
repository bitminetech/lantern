import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CallSort

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
theorem run (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path) :
    ∃ f : Final, Walk e.sail e.cpu f.sail f.cpu (trace e a last path) ∧
      (Returned e f ∧ SystemRegistersAgree e.sail f.sail) ∧ Result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬Writable a q → f.cpu.mem q = m q) := by
  obtain ⟨v,t,h,steps,res,keep⟩ := route ha he sched (funext ha.2.memory) (Ready.initial ha) (fun _ _ _ => rfl)
      (ha.2.argRegs 0 (by change 0 < 4; decide))
      (ha.2.argRegs 1 (by change 1 < 4; decide))
      (ha.2.argRegs 2 (by change 2 < 4; decide))
      (ha.2.argRegs 3 (by change 3 < 4; decide))

  by_cases sort : last = .sort
  · subst last
    obtain ⟨f,ret,rt,result,frame⟩ := runSort ha he h keep res
    exact ⟨f,steps.1 ret,⟨rt.1,steps.2.trans rt.2⟩,result,frame⟩
  have atRet : returnAt last = 240 ∨ returnAt last = 248 := by
    cases last <;> first | decide | contradiction
  have ex : Unchanged m a t.mem ∧ Result m a (t.reg 10).toNat t.mem := by
    cases last <;> first | exact res | contradiction
  have endTrace : suffix e a last = [quiet e (returnAt last)] := by
    cases last <;> first | rfl | contradiction
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h keep atRet
  rw [trace,endTrace]
  exact ⟨f,steps.1 ret,⟨hret.1,steps.2.trans hret.2⟩,by rw [st,same];exact ex.2,by rw [same];exact ex.1⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
