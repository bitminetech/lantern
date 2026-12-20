import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Assemble


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def probeLog (e : Setup) (a : Args) := (startQueryLog e a ++ copyLog e) ++ endQueryLog e a

theorem setupFind (ha : Admitted e m a) (he : Entry m a) (present : a.cache ≠ 0)
    (h : Ready e (beforeCopy e 82) u s) (anch : Anchor e a s)
    (before : Before (stack e.env) m s.mem) (key : Key m s.mem a (area e)) :
    ∃ v t, Ready e (findPC e) v t ∧ Segment e u s v t (probeLog e a) ∧
      Anchor e a t ∧ t.reg 10 = addr (a.cache+24) ∧
      t.reg 11 = addr (area e+96) ∧ t.reg 12 = addr (area e+224) ∧
      Before (stack e.env) m t.mem ∧ Saved e s t ∧
      Query m t.mem a (area e+96) ∧ u64At t.mem (area e+232) = a.cache+24 := by
  have hc := he.cache
  rw [ite_eq_right present] at hc
  obtain ⟨u₁,s₁,h₁,l₁,left,cache,src,dst,first⟩ := startQuery ha he hc h anch before
  obtain ⟨u₂,s₂,h₂,l₂,next,regs⟩ := copyKey ha hc h₁ first left.sp src dst
  have right : Anchor e a s₂ := ⟨(regs 2 (by decide)).trans left.sp,
    (regs 9 (by decide)).trans left.state,
    (regs 18 (by decide)).trans left.ep,
    (regs 22 (by decide)).trans left.cache,
    (regs 20 (by decide)).trans left.out,
    (regs 3 (by decide)).trans left.k3,
    (regs 4 (by decide)).trans left.k4,
    (regs 8 (by decide)).trans left.k8,
    (regs 27 (by decide)).trans left.k27⟩
  rw [show copyPC e+96 = beforeCopy e 206 by
    unfold copyPC beforeCopy;cases e.pr <;> rfl] at h₂
  obtain ⟨v,t,h₃,l₃,post⟩ := endQuery ha hc h₂ right next key
    ((regs 10 (by decide)).trans cache) ((regs 5 (by decide)).trans dst)
  exact ⟨v,t,h₃,(l₁.join l₂).join l₃,post⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
