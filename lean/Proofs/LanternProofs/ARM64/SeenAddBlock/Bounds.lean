import LanternProofs.ARM64.SeenAddBlock.Body

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




set_option maxHeartbeats 3200000

def stepBound (_m : Lantern.Reference.Memory) (a : Args) := 49 + (24*a.count+8)

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) :=
  preTrace e a l ++ body e a l s ++ tailTrace e m a

theorem callTrace (h : Layout e a l) (ent : Entry m a) (p : Ready e m a l s) :
    calls e (trace e m a l s) = ["lantern_seen_find_block"] := by
  have cl : calls e (body e a l s) = [] := (Lantern.ARM64.RootLookup.safety (child e l s) s.mem.read8 (callee e a) (p.data.entry ent)).silent
  unfold calls at cl
  unfold trace calls
  rw [List.filterMap_append,List.filterMap_append,cl]
  by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
    simp [preTrace,saveTrace,reserveEvent,row,tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,dispatchTrace,epilogue,atStep,row,h.name,miss,ok]

theorem stepsTrace (ent : Entry m a) (p : Ready e m a l s) :
    (trace e m a l s).length ≤ stepBound m a := by
  have len : (body e a l s).length ≤ 24*a.count + 8 := (Lantern.ARM64.RootLookup.safety (child e l s) s.mem.read8 (callee e a) (p.data.entry ent)).steps
  by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
    simp only [trace,stepBound,preTrace,saveTrace,reserveEvent,row,tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,dispatchTrace,epilogue,atStep,row,
      List.length_append,List.length_cons,List.length_nil,miss,ok,ite_true,ite_false] <;> omega

theorem stackTrace (v : Admit e m a) (ent : Entry m a) (p : Ready e m a l s) :
    stackUse e (trace e m a l s) ≤ bound a := by
  have safe := Lantern.ARM64.RootLookup.safety (child e l s) s.mem.read8 (callee e a) (p.data.entry ent)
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
  · revert before
    simp only [preTrace,saveTrace,reserveEvent,row,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or,or_imp]
    repeat' first | apply And.intro | (rintro rfl; first | exact same | exact diff)
  · have he : ev.low = addr (frameBase e a) := (safe.sp ev inside).trans p.sp
    rw [he];exact diff
  · revert after
    by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
      simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,dispatchTrace,epilogue,atStep,row,List.mem_cons,List.not_mem_nil,or_false,List.mem_append,
        miss,ok,ite_true,ite_false,false_or,or_imp] <;>
      repeat' first | apply And.intro | (rintro rfl; first | exact same | exact diff)

end Lantern.Proofs.ARM64.SeenAddBlock
