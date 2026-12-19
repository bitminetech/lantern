import LanternProofs.RISCV64.AddBuilderToRegistry.Scan
import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Return

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

theorem run (ha : admitted e m a) (he : Entry m a) :
    ∃ f : Final, Walk e.sail e.cpu f.sail f.cpu (trace e m a) ∧
      (Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1) ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
      (∀ q, ¬Writable a q → f.cpu.mem q = m q) := by
  obtain ⟨u0,s0,h0,p0,b0,k0,v0_10,v0_11,v0_12,v0_13,v0_14,v0_15,v0_17,v0_5,v0_16,v0_6⟩ := runInit ha he (Ready.initial ha) (funext ha.2.memory) (fun _ _ _ => rfl)
      (ha.2.argRegs 0 (by change 0 < 6; decide))
      (ha.2.argRegs 1 (by change 1 < 6; decide))
      (ha.2.argRegs 2 (by change 2 < 6; decide))
      (ha.2.argRegs 3 (by change 3 < 6; decide))
      (ha.2.argRegs 4 (by change 4 < 6; decide))
      (ha.2.argRegs 5 (by change 5 < 6; decide))
  obtain ⟨v,t,h,steps,keep,res,frame⟩ :=
    scan ha he 0 a.count (Nat.zero_add _) he.indexEq h0 b0 k0 v0_10 v0_11 v0_12 v0_13 v0_14 v0_15 v0_17 v0_5 v0_16 v0_6
  have path := p0.join steps
  obtain ⟨f,ret,hret,same,st⟩ := finish ha h keep (lastAt m a)
  exact ⟨f,path.1 ret,hret,by rw [st,same];exact res,by rw [same];exact frame⟩


end Lantern.Proofs.RISCV64.AddBuilderToRegistry
