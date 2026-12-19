import LanternProofs.RISCV64.GetBuilderWithdrawals.Route
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Return

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f : Final, Walk e.sail e.cpu f.sail f.cpu (trace e m a) ∧
      (Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1) ∧ Result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬Writable a q → f.cpu.mem q = m q) := by
  obtain ⟨v,t,h,path,keep,res,frame⟩ := route ha he (Ready.initial ha) (funext ha.2.memory) (fun _ _ _ => rfl)
      (ha.2.argRegs 0 (by change 0 < 4; decide))
      (ha.2.argRegs 1 (by change 1 < 4; decide))
      (ha.2.argRegs 2 (by change 2 < 4; decide))
      (ha.2.argRegs 3 (by change 3 < 4; decide))
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h keep (lastAt a)
  exact ⟨f,path.1 ret,hret,by rw [st,same];exact res,by rw [same];exact frame⟩



end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
