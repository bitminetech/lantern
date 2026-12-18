import LanternProofs.X86_64.ConsolidationUpdate.Run
import LanternProofs.X86_64.ConsolidationUpdate.ChildSafe

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {l : Site} {tr : Log} {f : Cpu}

def machine : Machine Args where
  Env := Contract.Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l

theorem tailSafe (ha : admitted e m a) (he : Entry .consolidation m a) : All e a (tailData e m a) := by
  have ret : All e a (retAcc e) := by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact returnSafe ha
  apply All.app
  · unfold gateData
    split
    · simp [All]
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact sk ha false 32 (by decide)
  · split
    · exact ret
    · apply All.app _ ret
      split
      · apply All.app (readSafe ha he)
        split
        · exact badSafe he
        · exact okSafe ha he
      · exact badSafe he

def trace (e : Env) (m : Memory) (a : Args) (tr : Log) :=
  before e a ++ (tr ++ tailLog e m a)

structure Path (e : Env) (m : Memory) (a : Args) (l : Site) (s t f : Cpu) (tr : Log) : Prop where
  pre : Call e m a s
  child : childView e a l s t tr
  post : Done e m a t f (tailLog e m a) (tailData e m a)

theorem execute (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l) :
    ∃ s t f tr, Path e m a l s t f tr := by
  obtain ⟨s,c⟩ := invoke ha hl
  obtain ⟨t,tr,o,r⟩ := runLimit ha he hl c
  obtain ⟨f,d⟩ := afterCall ha he hl r
  exact ⟨s,t,f,tr,c,o,d⟩

theorem Path.run (hl : Layout e a l) (w : Path e m a l s t f tr) :
    Run e.fetch e.cpu (trace e m a tr) f :=
  w.pre.run.append ((childRun hl w.child).1.append w.post.run)

theorem Path.closed (hl : Layout e a l) (w : Path e m a l s t f tr) :
    closes 0 (trace e m a tr) = true := by
  have no : ∀ x ∈ prep e, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [prep,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact Lantern.Proofs.X86_64.BalanceChurn.closes_call_compose (tC:=tr) (tPost:=tailLog e m a) (pCall:=entry e 34 (i34 (later a)))
    no rfl rfl (childRun hl w.child).2 w.post.closed

theorem Path.seen (hl : Layout e a l) (w : Path e m a l s t f tr) :
    obs e.cpu (trace e m a tr) = obs e.cpu (before e a) ++ (obs s tr ++ obs t (tailLog e m a)) := by
  unfold trace obs
  rw [List.map_append,List.map_append,observe_append,run_foldl_eq w.pre.run,
    observe_append,run_foldl_eq (childRun hl w.child).1]

theorem Path.safeLog (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (w : Path e m a l s t f tr) : SafeLog e a (obs e.cpu (trace e m a tr)) := by
  rw [w.seen hl]
  apply (w.pre.good ha).join
  apply (childSafe ha he hl w.pre w.child).join
  apply localSafeLog w.post.bound w.post.accesses (tailSafe ha he)
  rw [w.post.calls];simp

theorem calcLen (e : Env) (y : ChurnQueue.Input) : (calcLog e y).length ≤ 21 := by
  unfold calcLog
  split
  · exact of_decide_eq_true (by rfl)
  split
  · exact of_decide_eq_true (by rfl)
  split
  · exact of_decide_eq_true (by rfl)
  split
  · split <;> exact of_decide_eq_true (by rfl)
  · exact of_decide_eq_true (by rfl)

theorem total (ha : admitted e m a) (he : Entry .consolidation m a) (w : Path e m a l s t f tr) :
    (trace e m a tr).length ≤ stepBound m a := by
  have bound := childSteps ha he w.pre w.child
  have gate : (gateLog e m a).length ≤ 5 := by unfold gateLog;split <;> exact of_decide_eq_true (by rfl)
  have done' : (updateLog e m a).length ≤ 36 := by
    have cl := calcLen e (x m a)
    unfold updateLog
    split <;> simp only [List.length_append,show (readLog e a).length = 9 from rfl,
      show (badLog e).length = 1 from rfl, show (okLog e a).length = 6 from rfl] <;> omega
  rw [trace,List.length_append,List.length_append,stepBound,show (before e a).length = 9 from rfl]
  unfold tailLog
  split
  · rw [List.length_append,show (recover e).length = 2 from rfl];omega
  split <;> simp only [List.length_append,show (returnLog e).length = 3 from rfl,
    show (badLog e).length = 1 from rfl] <;> omega

set_option linter.constructorNameAsVariable false in
theorem rolled {b : Reference.Memory} {st : Nat} (res : result .consolidation m a st b)
    (bad : st ≠ 0) : ∀ q, Within a.state a.stateBytes q → b q = m q := by
  unfold result at res
  split at res
  · exact res.2.2.2
  · exact (bad res.1).elim


set_option maxHeartbeats 4500000 in
set_option linter.constructorNameAsVariable false in
theorem equal : (spec .consolidation).Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨l,hl⟩ := ha.1
  obtain ⟨s,t,f,tr,h⟩ := execute ha he hl
  have run := h.run hl
  have cl := h.closed hl
  refine ⟨⟨f,Contract.project e f (trace e m a tr),trace e m a tr,run,cl,rfl⟩,?_⟩
  intro g out ex
  change Cpu at g
  obtain ⟨ys,other,closed,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := closes_unique other closed run cl
  have ok := h.safeLog ha he hl
  refine ⟨{
    result := ?_
    writes := fun q hq => .inl (ok.access true q hq)
    reads := fun q hq => Or.imp id Or.inl (ok.access false q hq)
    unchanged := fun q nw _ ns => (h.post.frame q nw fun hl => ns (inStack ha hl)).trans (ha.2.1.memory q)
    rollback := ?_
    noFailedEffects := fun _ => rfl
    calls := ok.names
    stack := ?_
    steps := total ha he h
    effects := rfl },h.post.ret⟩
  · with_reducible
      simp only [spec,Contract.project]
      exact h.post.res
  · dsimp only [spec,Contract.project]
    with_reducible exact rolled (m:=m) (a:=a) (st:=((show Cpu from g).regs.get .rax).toNat) (b:=(show Cpu from g).mem.read) h.post.res
  · have hb := stackUse_le_of_all e (obs e.cpu (trace e m a tr)) 280 ok.low
    dsimp only [spec,Contract.project]
    exact Nat.le_trans hb (by change 280 ≤ 288 + GetTotalActiveBalance.stackBytes .x86_64;decide)

end Lantern.Proofs.X86_64.ConsolidationUpdate
