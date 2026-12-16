import LanternProofs.ARM64.DbFindRoot.Return

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open Lantern.Reference (Memory)

def stepBound (m : Lantern.Reference.Memory) (a : Args) := 14 + Lantern.ARM64.DbFind.stepBound m a

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  preTrace e a l ++ body e a l m ++ suffixTrace e m a

theorem callTrace (h : Layout e a l) (ent : Entry m a) :
    calls e (trace e m a l) = ["lantern_db_find"] := by
  have cl : calls e (body e a l m) = [] := (Lantern.ARM64.DbFind.safety (model e a l) m a ent.toEntry).silent
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  by_cases ok : found m a = missing <;> simp [preTrace,saveTrace,reserveEvent,row,suffixTrace,testTrace,calcTrace,writeTrace,epilogue,atStep,h.name,ok]

theorem stepsTrace (e : Env) (l : Site) (ent : Entry m a) :
    (trace e m a l).length ≤ stepBound m a := by
  have len : (body e a l m).length ≤ Lantern.ARM64.DbFind.stepBound m a :=
    (Lantern.ARM64.DbFind.safety (model e a l) m a ent.toEntry).steps
  by_cases ok : found m a = missing <;>
    simp only [trace,stepBound,preTrace,saveTrace,reserveEvent,row,suffixTrace,testTrace,calcTrace,writeTrace,epilogue,atStep,List.length_append,List.length_cons,List.length_nil,
      ok,ite_true,ite_false] <;> omega

theorem stackTrace (l : Site) (v : Admit e m a) (ent : Entry m a) :
    stackUse e (trace e m a l) ≤ bound a := by
  have safe := Lantern.ARM64.DbFind.safety (model e a l) m a ent.toEntry
  have rm := room v
  have diff : (e.state.sp - addr (frameBase e a)).toNat ≤ bound a := by
    have eq : e.state.sp = addr (frameBase e a) + addr (own a) := by
      rw [frameAddress,rm.1];simp [addr]
    rw [eq,show ∀ x y : BitVec 64, x+y-x = y from by intros;bv_omega,BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le ..) rm.2.2
  have same : (e.state.sp - e.state.sp).toNat ≤ bound a := by simp
  apply stackUse_le_of_all
  intro ev hev
  simp only [trace,List.mem_append] at hev
  rcases hev with (before|inside)|after
  · simp only [preTrace,saveTrace,reserveEvent,row,suffixTrace,testTrace,calcTrace,writeTrace,epilogue,atStep,List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at before
    rcases before with ((rfl|rfl)|rfl)|(rfl|rfl) <;> first | exact same | exact diff
  · have he : ev.low = addr (frameBase e a) := safe.sp ev inside
    rw [he];exact diff
  · revert after
    by_cases ok : found m a = missing <;>
      simp only [preTrace,saveTrace,reserveEvent,row,suffixTrace,testTrace,calcTrace,writeTrace,epilogue,atStep,List.mem_cons,List.not_mem_nil,or_false,List.mem_append,
        ok,ite_true,ite_false,false_or,or_imp] <;>
      repeat' first | apply And.intro | (rintro rfl; first | exact same | exact diff)

end Lantern.Proofs.ARM64.DbFindRoot
