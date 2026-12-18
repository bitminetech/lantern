import LanternProofs.RISCV64.ConsolidationUpdate.Run
import LanternProofs.RISCV64.ConsolidationUpdate.Local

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
theorem calcSafe (ha : admitted e m a) (y : ChurnQueue.Input) : Safe e a (calcLog e y) := by
  have choose : Safe e a (selectLog e y) := by
    unfold selectLog
    apply (quietSafe ha 108).join
    split
    · exact quietSafe ha 120
    · exact (quietSafe ha 112).join (quietSafe ha 116)
  unfold calcLog
  apply (choose.join (quietSafe ha 124)).join
  split
  · exact quietSafe ha 184
  apply (quietSafe ha 128).join
  split
  · exact nilSafe
  apply ((((((quietSafe ha 132).join (quietSafe ha 136)).join (quietSafe ha 140)).join (quietSafe ha 144)).join (quietSafe ha 148)).join (quietSafe ha 152)).join
  split
  · exact nilSafe
  apply ((((quietSafe ha 156).join (quietSafe ha 160)).join (quietSafe ha 164)).join (quietSafe ha 168)).join
  split
  · apply ((quietSafe ha 172).join (quietSafe ha 176)).join
    split
    · exact nilSafe
    · exact (quietSafe ha 180).join (quietSafe ha 184)
  · exact nilSafe

theorem tailSafe (ha : admitted e m a) (he : Entry .consolidation m a) : Safe e a (tailLog e m a) := by
  have gate : Safe e a (gateLog e m a) := by
    unfold gateLog
    apply ((quietSafe ha 44).join (quietSafe ha 48)).join
    split
    · exact nilSafe
    apply localSafe ha
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> exact .inr rfl
    · intro x hx
      change x ∈ [DataAccess.mk false (addr (low e+24)) 8] at hx
      obtain rfl := List.mem_singleton.mp hx
      exact onStack ha false 24 (by decide)
    · change ∀ c ∈ ([] : List String), c ∈ (spec .consolidation).callees
      simp
  apply gate.join
  split
  · exact recoverSafe ha
  apply Safe.join _ ((quietSafe ha 220).join (recoverSafe ha))
  split
  · have addrSafe : Safe e a (addressLog e) := (((((quietSafe ha 80).join (quietSafe ha 84)).join (quietSafe ha 88)).join (quietSafe ha 92)).join (quietSafe ha 96))
    apply ((((readSafe ha he).join addrSafe).join (queueSafe ha he)).join (calcSafe ha _)).join
    split
    · exact badSafe ha he
    · exact okSafe ha he
  · exact badSafe ha he

def stepBound (m : Reference.Memory) (a : Args) := 59 + Lantern.Proofs.RISCV64.EarlierConsolidation.stepBound m a.toLimit

theorem calcLen (e : Env) (y : ChurnQueue.Input) : (calcLog e y).length ≤ 19 := by
  have choose : (selectLog e y).length ≤ 3 := by
    unfold selectLog;split <;> exact of_decide_eq_true (by rfl)
  unfold calcLog
  rw [List.length_append]
  have h : (selectLog e y ++ [quiet e 124]).length ≤ 4 := by simp;omega
  repeat' first | split | (simp only [List.length_append,List.length_cons,List.length_nil];omega)

theorem steps (ha : admitted e m a) (he : Entry .consolidation m a) (h : Call e m a u s)
    (w : Ran e m a l u s v t xs) : (trace e m a xs).length ≤ stepBound m a := by
  have eq : GetTotalActiveBalance.validatorsCount m a.toBalance =
      GetTotalActiveBalance.validatorsCount s.mem (childArgs a (tmp e)).toBalance :=
    (h.inputs ha he).limits.base.count
  have bd : xs.length ≤ Lantern.Proofs.RISCV64.EarlierConsolidation.stepBound m a.toLimit := by
    unfold Lantern.Proofs.RISCV64.EarlierConsolidation.stepBound Lantern.Proofs.RISCV64.BalanceChurn.stepBound _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound
    rw [eq];exact w.steps
  have gate : (gateLog e m a).length ≤ 4 := by unfold gateLog;split <;> exact of_decide_eq_true (by rfl)
  have update : (updateLog e m a).length ≤ 37 := by
    have cl := calcLen e (x m a)
    unfold updateLog
    split <;> simp only [List.length_append,show (readLog e a).length = 5 from rfl,
      show (addressLog e).length = 5 from rfl,show (queueLog e a).length = 2 from rfl,
      show (badLog e a).length = 2 from rfl,show (okLog e a).length = 6 from rfl] <;> omega
  rw [trace,List.length_append,List.length_append,stepBound,show (before e a).length = 11 from rfl]
  unfold tailLog
  split
  · rw [List.length_append,show (recover e).length = 3 from rfl];omega
  split <;> simp only [List.length_append,show (returnLog e).length = 4 from rfl,
    show (badLog e a).length = 2 from rfl] <;> omega

set_option linter.constructorNameAsVariable false in
theorem rolled {b : Reference.Memory} {st : Nat} (res : result .consolidation m a st b)
    (bad : st ≠ 0) : ∀ q, Within a.state a.stateBytes q → b q = m q := by
  unfold result at res
  split at res
  · exact res.2.2.2
  · exact (bad res.1).elim


set_option linter.constructorNameAsVariable false in
theorem equal : (spec .consolidation).Equal .riscv64 stepBound machine := by
  intro e m a he adm
  change Entry .consolidation m a at he
  obtain ⟨ha,l,hl⟩ : admitted e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨u,s,v,t,tr,f,h,w,d⟩ := run ha he hl
  have ok : Safe e a (trace e m a tr) := (beforeSafe ha hl).join ((childSafe ha he h w).join (tailSafe ha he))
  refine ⟨⟨f,Contract.project e f.cpu (trace e m a tr),trace e m a tr,ha.1.exec.symm ▸ d.walk,rfl⟩,?_⟩
  intro g r ex
  change Final at g
  obtain ⟨ys,other,rfl⟩ := ex
  rw [ha.1.exec] at other
  obtain ⟨z1,z2,rfl⟩ := d.walk.unique other
  have same : g = f := by cases g;cases f;exact congr (congrArg Final.mk z1.symm) z2.symm
  subst g
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ ns => d.frame q nw ns
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := steps ha he h w
    effects := rfl },d.ret⟩
  · dsimp only [spec,Contract.project]
    with_reducible exact d.res
  · dsimp only [spec,Contract.project]
    with_reducible exact rolled (m:=m) (a:=a) (st:=(f.cpu.reg 10).toNat) (b:=f.cpu.mem) d.res
  · dsimp only [Contract.project,spec]
    exact Nat.le_trans (stackUse_le_of_all e (trace e m a tr) 288 ok.low) (by change 288 ≤ 416;decide)

end Lantern.Proofs.RISCV64.ConsolidationUpdate
