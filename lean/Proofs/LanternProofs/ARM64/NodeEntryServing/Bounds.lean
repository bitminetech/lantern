import LanternProofs.ARM64.NodeEntryServing.Body

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


open Lantern.Reference (Memory)

def stepBound (m : Lantern.Reference.Memory) (a : Args) := 18 + Lantern.ARM64.NodeServing.stepBound m (query a 72) +
  Lantern.ARM64.NodeServing.stepBound m (query a 216)

theorem stepsTrace (e : Env) (l : Site) (ent : Entry m a) :
    (trace e m a l).length ≤ stepBound m a := by
  have len72 : (body e a l m 72).length ≤ Lantern.ARM64.NodeServing.stepBound m (query a 72) := (Lantern.ARM64.NodeServing.safety (model e a l) m (query a 72) (ent.callee (.inl rfl))).steps
  have len216 : (body e a l m 216).length ≤ Lantern.ARM64.NodeServing.stepBound m (query a 216) := (Lantern.ARM64.NodeServing.safety (model e a l) m (query a 216) (ent.callee (.inr rfl))).steps
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [trace,stepBound,preTrace,saveTrace,reserveEvent,row,epilogue,atStep,retryTrace,testTrace,List.length_append,List.length_cons,List.length_nil,
      ok,ite_true,ite_false] <;> omega

theorem callTrace (h : Layout e a l) (ent : Entry m a) :
    calls e (trace e m a l) = ["lantern_node_serving"] ++
      (if NodeServing.ref m (query a 72) = 0 then ["lantern_node_serving"] else []) := by
  have cl72 : calls e (body e a l m 72) = [] := (Lantern.ARM64.NodeServing.safety (model e a l) m (query a 72) (ent.callee (.inl rfl))).silent
  have cl216 : calls e (body e a l m 216) = [] := (Lantern.ARM64.NodeServing.safety (model e a l) m (query a 216) (ent.callee (.inr rfl))).silent
  unfold calls at cl72 cl216
  unfold trace calls
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [ok,ite_true,ite_false,List.filterMap_append,cl72,cl216] <;>
    simp [preTrace,saveTrace,reserveEvent,row,epilogue,atStep,retryTrace,testTrace,h.name]

theorem stackTrace (l : Site) (v : Admit e m a) (ent : Entry m a) :
    stackUse e (trace e m a l) ≤ bound a := by
  have rm := room v
  have diff : (e.state.sp - addr (frameBase e a)).toNat ≤ bound a := by
    have eq : e.state.sp = addr (frameBase e a) + addr (own a) := by
      rw [frameAddress,rm.1];simp [addr]
    rw [eq,show ∀ x y : BitVec 64, x+y-x = y from by intros;bv_omega,BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le ..) rm.2.2
  have same : (e.state.sp - e.state.sp).toNat ≤ bound a := by simp
  apply stackUse_le_of_all
  intro ev hev
  have at72 (h : ev ∈ body e a l m 72) : ev.low = addr (frameBase e a) :=
    ((Lantern.ARM64.NodeServing.safety (model e a l) m (query a 72) (ent.callee (.inl rfl))).sp ev h)
  have at216 (h : ev ∈ body e a l m 216) : ev.low = addr (frameBase e a) :=
    ((Lantern.ARM64.NodeServing.safety (model e a l) m (query a 216) (ent.callee (.inr rfl))).sp ev h)
  revert hev
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [trace,preTrace,saveTrace,reserveEvent,row,epilogue,atStep,retryTrace,testTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      ok,ite_true,ite_false,false_or,or_imp] <;>
    repeat' first | apply And.intro | (rintro rfl; first | exact same | exact diff) |
      (intro ht; (first | rw [at72 ht] | rw [at216 ht]); exact diff)

end Lantern.Proofs.ARM64.NodeEntryServing
