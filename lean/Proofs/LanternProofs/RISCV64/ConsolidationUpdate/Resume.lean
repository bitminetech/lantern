import LanternProofs.RISCV64.ConsolidationUpdate.Invoke

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

variable {l : Site} {xs : List Event}
abbrev x (m : Reference.Memory) (a : Args) := input .consolidation m a
def codeAt (m : Reference.Memory) (a : Args) := BalanceCall.status m a.toBalance

structure Base (e : Env) (m : Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e (mode a) i u s
  original : Original e m s.mem
  held : Held e s
  saved : Saved e s.mem

structure Resume (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU) : Prop
    extends Base e m a 44 u s where
  status : (s.reg 10).toNat = codeAt m a
  rate : codeAt m a = Status.OK → HoldsU64 s.mem (tmp e) (x m a).rate

theorem reload (ha : admitted e m a) (same : Original e m b) :
    Placed (mode a) ramWindowPred (start e) b := by
  have code := ha.1.code.mp ha.2.imageRead
  refine ⟨code.window,code.aligned,?_,code.mapped⟩
  intro j hj
  have im : image e (start e + addr j) := by
    apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
    rw [ha.1.text];split <;> omega
  exact (same _ (fun sk => (ha.2.stackApart _ sk).1 im)).trans ((ha.2.memory _).symm.trans (code.loaded j hj))

theorem resume (ha : admitted e m a) (h : Call e m a u s) (ran : Ran e m a l u s v t xs) :
    Resume e m a v t := by
  have mem : (sub e a l u s).cpu = s := by unfold sub;split <;> rfl
  have ret := ran.ret
  unfold Returned at ret
  rw [mem] at ret
  have orig : Original e m t.mem := fun q nq =>
    (ran.frame q (fun v => nq (tmpIn ha v)) (fun sk => nq (childStack ha h sk).1)).trans (h.original q nq)
  have agree := Lantern.Proofs.RISCV64.ActivationChurn.agreed ran.walk
  rw [ha.1.read] at agree
  have kept : Held e t := fun j hj ne => (ret.2 j hj).trans (h.held _ hj ne)
  refine ⟨⟨⟨⟨reload ha orig,agree,ran.board⟩,ret.1.trans h.ra,(ret.2 2 (by decide)).trans h.sp⟩,orig,kept,?_⟩,
    ran.status,fun ok => ran.val (ran.status.trans ok)⟩
  have slot (i : Nat) (fit : i+8 ≤ 64) (sep : i+8 ≤ 32 ∨ 40 ≤ i) :
      u64At t.mem (low e + i) = u64At s.mem (low e + i) := by
    apply wordEq (localFit ha fit)
    intro q hq
    apply ran.frame
    · unfold Within tmp at *;omega
    · exact fun sk => (childStack ha h sk).2 (by unfold Within at *;omega)
  unfold Saved
  rw [slot 48 (by decide) (by decide),slot 0 (by decide) (by decide),slot 8 (by decide) (by decide),
    slot 16 (by decide) (by decide),slot 24 (by decide) (by decide)]
  exact h.saved

end Lantern.Proofs.RISCV64.ConsolidationUpdate
