import LanternProofs.ConsolidationsAgreement
import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Traverse

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}

variable {path : Tape}

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a.mode 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result a (t.reg 10).toNat t.mem := by
  have read : Progress m a s.mem a.balances := by rw [orig];exact Lantern.Proofs.ProcessPendingConsolidations.begin he
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13,v1_14,v1_28,v1_7⟩ := runInit ha he read h keep g10 g11 g12 g13
  cases sched with
  | @go k err ys hist =>
    have read1 : Progress m a s1.mem a.balances := by rw [b1];exact read
    obtain ⟨u2,s2,h2,p2,b2,k2,xsDone,qDone,output,st⟩ := traverseAll ha he hist (Nat.zero_add _) read1 h1 k1 v1_10 v1_11 v1_12 v1_13 v1_14 v1_28 v1_7
    exact ⟨u2,s2,h2,p1.join (p2),b2,k2,by rw [st];exact ⟨rfl,k,ys,err,hist,output,xsDone,qDone,agreement he hist⟩⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
